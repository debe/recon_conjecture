#include <stdio.h>
#include <stdlib.h>
#include <string.h>
/* number of Hamiltonian cycles (undirected) via Held-Karp from vertex 0 */
int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "r"); int n; fscanf(f, "%d", &n);
  int a[32][32]; for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) fscanf(f, "%d", &a[i][j]);
  int m = n - 1; size_t S = (size_t)1 << m;
  unsigned long long *dp = calloc(S * m, sizeof(unsigned long long));
  for (int v = 0; v < m; v++) if (a[0][v + 1]) dp[((size_t)1 << v) * m + v] = 1;
  for (size_t mask = 1; mask < S; mask++)
    for (int v = 0; v < m; v++) {
      unsigned long long c = dp[mask * m + v]; if (!c || !(mask >> v & 1)) continue;
      for (int w = 0; w < m; w++) if (!(mask >> w & 1) && a[v + 1][w + 1])
        dp[(mask | ((size_t)1 << w)) * m + w] += c;
    }
  unsigned long long tot = 0;
  for (int v = 0; v < m; v++) if (a[v + 1][0]) tot += dp[(S - 1) * m + v];
  printf("%s directed-from-0 closed: %llu  undirected Ham cycles: %llu\n", argv[1], tot, tot / 2);
  return 0;
}
