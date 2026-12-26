/* Round 65, line AVG: exhaustive enumeration of the data of r64 `LocalClass` for ONE closed-walk support W.
   (script only; nothing here is a result)
   stdin: n ; tau[0..n-1] ; n rows of 0/1 adjacency ; wn ; wn representatives (a < tau a) ; kmax0 ; kmax1
   Data: U subset of V meeting every pair {a, tau a}, a in W, |U| <= kmax0 (J = [], range k + 2 s0 <= n),
         root x in U; realisations = injective phi : U -> V, phi(x) = x, G.Adj(phi u, phi v) <-> G.Adj(u, v).
   bad[u] = #{phi : phi(u) not in {u, tau u}}.
   COUNT (best A = one vertex of U per pair of W, minimising): sum_pairs min_u bad[u] < real.
   One pin w (|U| <= kmax1, range k + 3 s0 <= n): realisations with phi(w) in {w, tau w}:
         real_w = real - bad[w], bad_w[u] = bad[u] - both[w][u]. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint32_t u32;
static int n, tau[32], wn, wrep[32], kmax0, kmax1;
static u32 adj[32], FULL;
static int ord[32], k, img[32];
static u32 used;
static long long real_, bad[32], both[32][32];
static int needpairs;
static void rec(int i) {
  if (i == k) {
    real_++;
    int mv[32], nm = 0;
    for (int j = 0; j < k; j++) { int u = ord[j]; if (img[j] != u && img[j] != tau[u]) mv[nm++] = u; }
    for (int a = 0; a < nm; a++) { bad[mv[a]]++; if (needpairs) for (int b = 0; b < nm; b++) both[mv[a]][mv[b]]++; }
    return;
  }
  int u = ord[i];
  u32 cand = ~used & FULL;
  for (int j = 0; j < i; j++) { if (adj[u] >> ord[j] & 1) cand &= adj[img[j]]; else cand &= ~adj[img[j]]; if (!cand) return; }
  while (cand) { int y = __builtin_ctz(cand); cand &= cand - 1; img[i] = y; used |= 1u << y; rec(i + 1); used &= ~(1u << y); }
}
static long long ndata, nrigid, ncount, ndata1, ncount1;
static long long Real[33], BadAll[33], BadMin[33], Nd[33], Nrig[33], Ncnt[33];
static u32 firstU = 0; static int firstx = -1; static long long firstreal, firstmin;
static u32 firstU1 = 0; static int firstx1 = -1, firstw1 = -1;
static u32 rigU = 0; static int rigx = -1;
static void datum(u32 U) {
  int vs[32], kk = 0;
  for (int v = 0; v < n; v++) if (U >> v & 1) vs[kk++] = v;
  k = kk;
  for (int xi = 0; xi < kk; xi++) {
    int x = vs[xi];
    /* greedy order */
    u32 placed = 1u << x; ord[0] = x;
    for (int i = 1; i < kk; i++) {
      int best = -1, bs = -1;
      for (int j = 0; j < kk; j++) { int v = vs[j]; if (placed >> v & 1) continue;
        int sc = __builtin_popcount(adj[v] & placed) * 64 + __builtin_popcount(adj[v] & U);
        if (sc > bs) { bs = sc; best = v; } }
      ord[i] = best; placed |= 1u << best;
    }
    real_ = 0; for (int j = 0; j < kk; j++) bad[vs[j]] = 0;
    needpairs = (kk <= kmax1);
    if (needpairs) for (int a = 0; a < kk; a++) for (int b = 0; b < kk; b++) both[vs[a]][vs[b]] = 0;
    img[0] = x; used = 1u << x; rec(1);
    long long minsum = 0, allsum = 0; int rigid = 1;
    for (int i = 0; i < wn; i++) {
      int a = wrep[i], b = tau[a]; long long m = -1;
      if (U >> a & 1) { m = bad[a]; allsum += bad[a]; if (bad[a]) rigid = 0; }
      if (U >> b & 1) { if (m < 0 || bad[b] < m) m = bad[b]; allsum += bad[b]; if (bad[b]) rigid = 0; }
      minsum += m;
    }
    ndata++; Nd[kk]++; Real[kk] += real_; BadAll[kk] += allsum; BadMin[kk] += minsum;
    if (rigid) { nrigid++; Nrig[kk]++; if (rigx < 0) { rigU = U; rigx = x; } }
    if (minsum < real_) { ncount++; Ncnt[kk]++; if (firstx < 0) { firstU = U; firstx = x; firstreal = real_; firstmin = minsum; } }
    if (needpairs) {
      for (int wi = 0; wi < kk; wi++) {
        int w = vs[wi]; if (w == x) continue;
        long long rw = real_ - bad[w], ms = 0;
        for (int i = 0; i < wn; i++) {
          int a = wrep[i], b = tau[a]; long long m = -1;
          if (U >> a & 1) m = bad[a] - both[w][a];
          if (U >> b & 1) { long long t = bad[b] - both[w][b]; if (m < 0 || t < m) m = t; }
          ms += m;
        }
        ndata1++;
        if (ms < rw) { ncount1++; if (firstx1 < 0) { firstU1 = U; firstx1 = x; firstw1 = w; } }
      }
    }
  }
}
static int restv[32], nrest;
static void extras(int i, u32 U, int sz) {
  if (i == nrest) { datum(U); return; }
  extras(i + 1, U, sz);
  if (sz + 1 <= kmax0) extras(i + 1, U | 1u << restv[i], sz + 1);
}
static void pairs(int i, u32 U, int sz) {
  if (sz > kmax0) return;
  if (i == wn) { extras(0, U, sz); return; }
  int a = wrep[i], b = tau[a];
  pairs(i + 1, U | 1u << a, sz + 1);
  pairs(i + 1, U | 1u << b, sz + 1);
  pairs(i + 1, U | 1u << a | 1u << b, sz + 2);
}
static void pmask(u32 U) { printf("["); int f = 1; for (int v = 0; v < n; v++) if (U >> v & 1) { printf(f ? "%d" : ",%d", v); f = 0; } printf("]"); }
int main(void) {
  if (scanf("%d", &n) != 1) return 1;
  FULL = (n == 32) ? 0xFFFFFFFFu : ((1u << n) - 1);
  for (int i = 0; i < n; i++) scanf("%d", &tau[i]);
  for (int i = 0; i < n; i++) { char s[64]; scanf("%s", s); adj[i] = 0; for (int j = 0; j < n; j++) if (s[j] == '1') adj[i] |= 1u << j; }
  scanf("%d", &wn); u32 wm = 0;
  for (int i = 0; i < wn; i++) { scanf("%d", &wrep[i]); wm |= 1u << wrep[i] | 1u << tau[wrep[i]]; }
  scanf("%d %d", &kmax0, &kmax1);
  nrest = 0; for (int v = 0; v < n; v++) if (!(wm >> v & 1)) restv[nrest++] = v;
  pairs(0, 0, 0);
  printf("data(J=[]) %lld rigid %lld count %lld | data(1 pin) %lld count %lld\n", ndata, nrigid, ncount, ndata1, ncount1);
  for (int kk = 0; kk <= n; kk++) if (Nd[kk])
    printf("  k=%d: data %lld rigid %lld count %lld ; uniform sums: realisations %lld, incidences(A = all over W) %lld, incidences(A = best transversal) %lld\n",
           kk, Nd[kk], Nrig[kk], Ncnt[kk], Real[kk], BadAll[kk], BadMin[kk]);
  if (firstx >= 0) { printf("  first COUNT datum: U="); pmask(firstU); printf(" root=%d real=%lld incidences=%lld\n", firstx, firstreal, firstmin); }
  if (rigx >= 0) { printf("  first RIGID datum: U="); pmask(rigU); printf(" root=%d\n", rigx); }
  if (firstx1 >= 0) { printf("  first 1-pin COUNT datum: U="); pmask(firstU1); printf(" root=%d pin=%d\n", firstx1, firstw1); }
  return 0;
}
