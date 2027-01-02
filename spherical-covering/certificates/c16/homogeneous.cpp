// Untrusted source generator for homogeneous.py. Only the positive quadrant
// is needed during generation; the exact residual replay uses both mirrors.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

typedef __int128 Int;
static const Int scale = (Int)1 << 100;
enum { NT = 36, NZ = 76, ORDER = 180 };
// The extra row/column are immutable zero padding.
typedef struct { Int c[NZ+1][NT+1]; } Plane;
#define MODES for (int j=0; j<NZ; ++j) for (int i=0; i<NT; ++i)
static Plane p[2][27], q[2][25], y, a, b, c, d, work, temp, zero;

static void emit(const Plane *f) {
    uint32_t nt=0, nz=0;
    MODES {
        Int v=f->c[j][i];
        if (v>256 || v< -256) {
            if (i>(int)nt) nt=i;
            if (j>(int)nz) nz=j;
        }
    }
    fwrite(&nt, sizeof nt, 1, stdout);
    fwrite(&nz, sizeof nz, 1, stdout);
    Int row[2*NT-1];
    for (int j=-(int)nz; j<=(int)nz; ++j) {
        for (int i=-(int)nt; i<=(int)nt; ++i) {
            Int v=f->c[abs(j)][abs(i)];
            row[i+(int)nt]=(v>256 || v< -256) ? v : 0;
        }
        if (fwrite(row, sizeof(Int), 2*nt+1, stdout)!=2*nt+1) abort();
    }
}

static Int tnum(const Int *r, int i) {
    return 2*r[i]+r[abs(i-1)]+r[i+1];
}

static Int znum(const Plane *f, int j, int i) {
    return 4*f->c[j][i]+11*(f->c[abs(j-1)][i]+f->c[j+1][i]);
}

static void tau(Plane *out, const Plane *f) {
    MODES out->c[j][i]=tnum(f->c[j],i)/164;
}

static void w(Plane *out, const Plane *f) {
    MODES out->c[j][i]=49*tnum(f->c[j],i)/3280;
}

static void z(Plane *out, const Plane *f) {
    MODES out->c[j][i]=znum(f,j,i)/8;
}

// Jacobi solve for 1+m*tau, |m/(82+m)| <= 23/105.
static void factor(Plane *out, const Plane *rhs, int m) {
    *out=*rhs;
    if (!m) return;
    for (int k=0; k<40; ++k) {
        Plane *v=(k%2) ? &work : out, *u=(k%2) ? out : &work;
        MODES u->c[j][i]=(164*rhs->c[j][i]-m*(v->c[j][abs(i-1)]+v->c[j][i+1]))/(164+2*m);
    }
}

// Neumann iteration for (1-tau*z^2)^(-1); tau*z^2 <= 3.25^2/41.
static void radial(Plane *out, const Plane *rhs) {
    *out=*rhs;
    for (int k=0; k<48; ++k) {
        z(&work,out);
        z(&temp,&work);
        MODES out->c[j][i]=rhs->c[j][i]+tnum(temp.c[j],i)/164;
    }
}

// Solve (1-tau*z^2) f' = (1-offset*tau) z f - linear. Keep powers
// of z/4 instead of z, so fixed precision is not lost in the Taylor tail.
static void seed(Plane *out, int offset, int linear) {
    static Int series[ORDER+1][NT+1];
    if (fread(series[0], sizeof(Int), NT, stdin)!=NT) abort();
    series[1][0]=-4*linear*scale;
    for (int k=0; k+2<=ORDER; ++k) {
        const Int *r=series[k];
        for (int i=0; i<NT; ++i)
            series[k+2][i]=16*(r[i]+(k-offset)*(tnum(r,i)/164))/(k+2);
    }
    *out=zero;
    for (int k=ORDER; k>=0; --k) {
        MODES work.c[j][i]=znum(out,j,i)/32;
        *out=work;
        for (int i=0; i<NT; ++i) out->c[0][i]+=series[k][i];
    }
    emit(out);
}

static const Plane *at(const Plane *planes, int i, int n) {
    return (i<0 || i>=n) ? &zero : planes+i;
}

int main(void) {
#ifdef _WIN32
    _setmode(_fileno(stdin),_O_BINARY);
    _setmode(_fileno(stdout),_O_BINARY);
#endif
    seed(&p[0][0],1,1); // M
    seed(&a,1,0);       // G
    seed(&q[1][0],0,1); // N
    a=zero;
    a.c[0][0]=scale;
    factor(&b,&a,-1);
    z(&c,&q[1][0]);
    MODES y.c[j][i]=b.c[j][i]-c.c[j][i];
    emit(&y);
    p[1][0]=q[1][0];
    w(&p[1][1],&y);

    for (int m=0; m<24; ++m) {
        Plane *P=p[m%2], *Q=q[m%2];
        // Descending degree in R/2.45 permits in-place parity replacement.
        for (int h=m+1; h>=0; --h) {
            const Plane *p0=at(P,h,m+1), *pm=at(P,h-1,m+1);
            const Plane *q0=at(Q,h,m), *qm=at(Q,h-1,m), *qmm=at(Q,h-2,m);
            z(&a,pm);
            w(&b,&a);
            MODES c.c[j][i]=p0->c[j][i]-b.c[j][i];
            tau(&a,&c);
            MODES c.c[j][i]-=a.c[j][i];
            z(&a,qm);
            w(&b,&a);
            MODES a.c[j][i]=q0->c[j][i]-2*b.c[j][i];
            tau(&b,&a);
            w(&a,qmm);
            w(&d,&a);
            MODES c.c[j][i]+=m*(b.c[j][i]+d.c[j][i]);
            if (h<=1) {
                a=zero;
                a.c[0][0]=scale;
                if (h==1) w(&b,&a);
                else {
                    z(&d,&a);
                    tau(&b,&d);
                }
                MODES c.c[j][i]+=(h ? 1 : -1)*b.c[j][i];
            }
            factor(&a,&c,m);
            radial(&Q[h],&a);
            emit(&Q[h]);
            w(&a,pm);
            MODES a.c[j][i]*=(m+1);
            if (!h) a.c[0][0]+=scale;
            factor(&b,&a,m);
            z(&a,&Q[h]);
            MODES y.c[j][i]=b.c[j][i]-a.c[j][i];
            emit(&y);
            w(&a,&y);
            if (h==m+1) P[h+1]=a;
            else MODES P[h+1].c[j][i]=Q[h+1].c[j][i]+a.c[j][i];
        }
        P[0]=Q[0];
    }
    return fflush(stdout)!=0;
}
