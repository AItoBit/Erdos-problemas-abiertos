#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

// Simultaneously check every prefix. uint32_t suffices since all values are <= N.
int main() {
    constexpr uint32_t N = 100000000;
    std::vector<uint32_t> phi(N+1), ends;
    for (uint32_t i=1; i<=N; ++i) phi[i]=i;
    for (uint32_t p=2; p<=N; ++p) {
        if (phi[p] != p) continue;
        for (uint32_t j=p; j<=N; j+=p) phi[j] -= phi[j]/p;
    }
    uint32_t pi=0, ties=0, last_tie=0;
    for (uint32_t n=1; n<=N; ++n) {
        const bool prime=n>1 && phi[n]==n-1;
        if (prime) ++pi;
        auto it=std::lower_bound(ends.begin(), ends.end(), phi[n]);
        const uint32_t rank=1+(it-ends.begin());
        if (it==ends.end()) ends.push_back(phi[n]);
        else *it=phi[n];
        if (n>=2 && ends.size()!=pi) {
            std::cerr << "Mismatch at " << n << '\n';
            return 1;
        }
        if (n>=2 && !prime && rank==pi) { ++ties; last_tie=n; std::cout << "tie " << n << std::endl; }
        if (n%10000000==0) std::cout << n << ' ' << pi << ' ' << ends.size()
            << ' ' << ties << ' ' << last_tie << '\n';
    }
}
