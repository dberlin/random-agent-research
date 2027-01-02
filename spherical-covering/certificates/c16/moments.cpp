// Untrusted numerical source for the exact C16 equation checks. Invoked by generate.py.
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using Real = __float128;
using Int = __int128;
using Uint = unsigned __int128;
constexpr int N = NODES, volume = N*N*N, order = 108;
constexpr Int scale = Int(1) << SCALE_BITS;
static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__);
static_assert(N == 64 && SCALE_BITS == 115 && CUT_BITS < SCALE_BITS);

Int read_int() {
    Int x;
    if (std::fread(&x, sizeof x, 1, stdin) != 1) std::abort();
    return x;
}

// x is independent of T when taking this first derivative.
struct Jet {
    Real val, dx;
    Jet(Real v=0, Real d=0) : val(v), dx(d) {}
};
Jet operator+(Jet a, Jet b) { return {a.val+b.val, a.dx+b.dx}; }
Jet operator-(Jet a, Jet b) { return {a.val-b.val, a.dx-b.dx}; }
Jet operator*(Jet a, Jet b) { return {a.val*b.val, a.val*b.dx+a.dx*b.val}; }
Jet operator*(Real a, Jet b) { return {a*b.val, a*b.dx}; }
Jet operator/(Jet a, Jet b) {
    Real inv = 1/b.val, v = a.val*inv;
    return {v, (a.dx-v*b.dx)*inv};
}

// M, Q1 and G solve (1-t*x^2) F_x = c*x*F - b.
struct Base {
    Real c, b, p[order+1];
    void init(Real t, int field, Real seed) {
        c = field == 1 ? 1 : 1-t;
        b = field == 2 ? 0 : 1;
        p[0] = seed;
        p[1] = -b;
        for (int j=0; j+2<=order; ++j) p[j+2] = p[j]*(c+j*t)/(j+2);
    }
    Jet at(Real t, Real x) const {
        Real v = p[order];
        for (int j=order-1; j>=0; --j) v = v*x+p[j];
        return {v, (c*x*v-b)/(1-t*x*x)};
    }
};

// Signed product divided by 2^115, toward zero. One factor is a cosine.
Int multiply(Int a, Int b) {
    Uint x = a<0 ? -a : a, y = b<0 ? -b : b;
    uint64_t x0=x, x1=x>>64, y0=y, y1=y>>64;
    Uint middle = Uint(x1)*y0 + Uint(y1)*x0 + ((Uint(x0)*y0)>>64);
    Int z = (Uint(x1)*y1 << (128-SCALE_BITS)) + (middle >> (SCALE_BITS-64));
    return (a<0) != (b<0) ? -z : z;
}

struct Transform {
    Int cosine[N][N/2];
    Real node[N];
    std::vector<Int> data = std::vector<Int>(volume);

    Transform() {
        Int table[N+1];
        for (auto &e : table) e = read_int();
        for (int k=0; k<N; ++k) for (int j=0; j<N/2; ++j) {
            int h = (2*j+1)*k % (4*N);
            if (h > 2*N) h = 4*N-h;
            cosine[k][j] = h>N ? -table[2*N-h] : table[h];
        }
        for (int j=0; j<N/2; ++j) {
            node[j] = Real(cosine[1][j])/scale;
            node[N-1-j] = -node[j];
        }
    }

    // DCT-II at Chebyshev zeros; the mean is the unhalved constant mode.
    void axis(int stride) {
        #pragma omp parallel for
        for (int line=0; line<N*N; ++line) {
            Int *a = data.data() + line/stride*(N*stride) + line%stride;
            Int even[N/2], odd[N/2];
            for (int j=0; j<N/2; ++j) {
                Int u=a[j*stride], v=a[(N-1-j)*stride];
                even[j]=u+v;
                odd[j]=u-v;
            }
            for (int k=0; k<N; ++k) {
                const Int *x = k%2 ? odd : even;
                Int s=0;
                for (int j=0; j<N/2; ++j) {
                    if (__builtin_add_overflow(s, multiply(x[j],cosine[k][j]), &s)) std::abort();
                }
                a[k*stride] = s/(k ? N/2 : N);
            }
        }
    }

    // Omit modes of weighted mass < 2^-CUT_BITS. Integer weights scaled by
    // 15000: base (1+4k^4/3, 1+2k²), recurrence (jet, partial jet).
    void emit(const std::vector<Jet>& field, int degree, bool base) {
        for (bool dx : {false, true}) {
            for (int n=0; n<volume; ++n) {
                Real v = dx ? field[n].dx : field[n].val;
                if (!(v > -32 && v < 32)) std::abort();
                data[n] = Int(v*scale);
            }
            for (int stride=1; stride<volume; stride*=N) axis(stride);
            for (int d=0; d<=degree; ++d) {
                std::array<unsigned char, 2+18*(N+1)*(N+2)/2> buf;
                uint16_t count=0;
                for (int i=0; i<=d; ++i) for (int j=0; i+j<=d; ++j) {
                    int k=d-i-j;
                    Int a=data[(i*N+j)*N+k];
                    int64_t w=k*k;
                    int64_t weight = base ? (dx ? 15000+30000*w : 15000+20000*w*w)
                                          : (dx ? 150+3*w : 15000+300*w+w*(w-1));
                    constexpr int64_t threshold = int64_t(15000) << (SCALE_BITS-CUT_BITS);
                    if ((a<0 ? -a : a) < (threshold+weight-1)/weight) continue;
                    auto p=buf.data()+2+18*count++;
                    p[0]=i;
                    p[1]=j;
                    __builtin_memcpy(p+2, &a, sizeof a);
                }
                __builtin_memcpy(buf.data(), &count, sizeof count);
                size_t size=2+18*count;
                if (std::fwrite(buf.data(), 1, size, stdout) != size) std::abort();
            }
        }
    }
};

int main(int argc, char **argv) {
    if (argc != 8) return 2;
    int offset=std::atoi(argv[1]), slope=std::atoi(argv[2]), rden=std::atoi(argv[3]);
    int tden=std::atoi(argv[4]), base=std::atoi(argv[5]), degree=std::atoi(argv[6]);
    int last=std::atoi(argv[7]);
    assert(base<N && degree<N && last>=1 && last<=25);
    Real midpoint=Real(read_int())/scale, den=read_int();
    Real seed[2][20];
    for (auto &p : seed) {
        p[0]=1;
        for (int k=1; k<=19; ++k) p[k]=Real(read_int())/den;
    }
    Transform transform;
    Base series[3][N];
    Real t[N], u[N*N], U[N*N], power[26][N];
    for (int j=0; j<N; ++j) {
        t[j]=(1+transform.node[j])/tden;
        power[0][j]=1;
        for (int m=1; m<=last; ++m) power[m][j]=power[m-1][j]*((1+transform.node[j])/2);
        for (int b=0; b<2; ++b) {
            Real z=seed[b][19];
            for (int k=18; k>=0; --k) z=z*t[j]+seed[b][k];
            series[b][j].init(t[j], b, midpoint*z);
        }
        series[2][j].init(t[j], 2, 1);
        for (int i=0; i<N; ++i) {
            Real r=(offset+slope*transform.node[i])/rden;
            u[i*N+j]=r*t[j];
            U[i*N+j]=(r*r-1)/(r*(1-t[j]));
        }
    }
    // Two parity predecessors. P0=M, Q1 is emitted exactly once, and the
    // absent P(-1) and Q0 terms have zero multipliers at m=1 and m=2.
    std::vector<Jet> P[2], Q[2], Y(volume);
    for (int p=0; p<2; ++p) { P[p].resize(volume); Q[p].resize(volume); }
    for (int b=0; b<3; ++b) {
        auto &field = b==0 ? P[0] : b==1 ? Q[1] : Y;
        #pragma omp parallel for
        for (int n=0; n<volume; ++n) {
            int j=n/N%N;
            field[n]=series[b][j].at(t[j], U[n/N]*power[1][n%N]);
        }
        transform.emit(field, base, true);
    }
    for (int m=1; m<=last; ++m) {
        auto &p=P[m%2], &q=Q[m%2];
        #pragma omp parallel for
        for (int n=0; n<volume; ++n) {
            int k=n%N;
            Real T=power[1][k], t0=t[n/N%N], u0=u[n/N], f=1+(m-2)*t0;
            Jet x(U[n/N]*T, 1);
            if (m>=2) {
                Jet s=1-t0*x*x, a=T-u0*x;
                q[n]=((1-t0)*a*p[n] + (m-2)*(t0*a*a+(u0*u0)*s)*q[n]
                      + power[m-2][k]*(u0-(t0*T)*x))/(f*s);
            }
            Y[n]=(power[m-1][k]+(m-1)*u0*p[n])/f - x*q[n];
            p[n]=T*q[n]+u0*Y[n];
        }
        if (m>=2) transform.emit(q, degree, false);
        transform.emit(Y, degree, false);
    }
    return std::fflush(stdout) != 0;
}
