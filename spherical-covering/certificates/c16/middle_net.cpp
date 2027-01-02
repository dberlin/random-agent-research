// Integer kernels for middle_net.py. Products accumulate without rounding;
// the Python caller charges half a tick for every final scalar division.
#include <stdint.h>
#include <stdlib.h>

#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif
#ifdef __cplusplus
extern "C" {
#endif

typedef int64_t I;
typedef __int128 Wide;

static int store(I *p, Wide value, int bits) {
    if (__builtin_add_overflow(value, (Wide)1 << (bits-1), &value)) return 1;
    value >>= bits;
    if (value <= INT64_MIN || value > INT64_MAX) return 1;
    *p=(I)value;
    return 0;
}

EXPORT void magnitude(uint64_t *out, const I *p, int n, int width) {
    for (int i=0; i<n; ++i) {
        unsigned __int128 s=0;
        for (int j=0; j<width; ++j) {
            Wide v=*p++;
            s+=(v<0 ? -v : v);
        }
        *out++=(uint64_t)s;
        *out++=(uint64_t)(s >> 64);
    }
}

EXPORT int transform(I *out, const I *p, const I *matrix, int rows, int size, int cols, int bits) {
    for (int r=0; r<rows; ++r, p+=size) {
        for (int i=0; i<cols; ++i) {
            Wide s=0;
            for (int j=0; j<size; ++j) {
                Wide v=(Wide)p[j]*matrix[i*size+j];
                if (__builtin_add_overflow(s,v,&s)) return 1;
            }
            if (store(out++,s,bits)) return 1;
        }
    }
    return 0;
}

// For one T power, multiply F[k,r,i] and Q[k,z,j] in the tau Chebyshev
// algebra, sum over k, and return a full untruncated [z,r,i+j] tensor.
EXPORT int contract(I *out, const I *fields, const I *moments,
                    int count, int nz, int nr, int nf, int nm, int bits) {
    int size=nf+nm-1;
    Wide *s=(Wide*)calloc(size,sizeof(Wide));
    if (!s) return 1;
    for (int z=0; z<nz; ++z) for (int r=0; r<nr; ++r) {
        for (int k=0; k<count; ++k) {
            const I *f=fields+(k*nr+r)*nf;
            const I *q=moments+(k*nz+z)*nm;
            for (int i=0; i<nf; ++i) if (f[i]) {
                for (int j=0; j<nm; ++j) if (q[j]) {
                    Wide v=(Wide)f[i]*q[j];
                    if (__builtin_add_overflow(s[i+j],v,&s[i+j]) ||
                        __builtin_add_overflow(s[abs(i-j)],v,&s[abs(i-j)])) goto fail;
                }
            }
        }
        for (int i=0; i<size; ++i) {
            if (store(out++,s[i],bits+1)) goto fail;
            s[i]=0;
        }
    }
    free(s);
    return 0;
fail:
    free(s);
    return 1;
}
#ifdef __cplusplus
}
#endif
