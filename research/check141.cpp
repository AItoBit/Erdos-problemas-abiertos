// Count consecutive-prime progressions using a segmented Eratosthenes sieve.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    using U = std::uint64_t;
    constexpr U N = 1000000000, block = 1 << 20;
    std::vector<U> primes;
    for (U p = 2; p*p <= N; ++p) {
        bool prime = true;
        for (auto q : primes) {
            if (q*q > p) break;
            if (p % q == 0) { prime = false; break; }
        }
        if (prime) primes.push_back(p);
    }
    U previous=0, gap=0, longest=0, best=0, start=0, total=0;
    std::array<U,12> count{}, first{};
    for (U lo=2; lo<=N; lo+=block) {
        U hi = std::min(N+1,lo+block);
        std::vector<unsigned char> composite(hi-lo);
        for (auto p : primes) {
            if (p*p >= hi) break;
            for (U j=std::max(p*p,((lo+p-1)/p)*p); j<hi; j+=p) composite[j-lo]=1;
        }
        for (U x=lo; x<hi; ++x) if (!composite[x-lo]) {
            if (total++) {
                if (x-previous == gap) ++longest;
                else longest=2;
                gap=x-previous;
                if (gap>best) { best=gap; start=previous; }
                for (U k=3; k<=std::min<U>(longest,11); ++k) {
                    if (!count[k]++) first[k]=x-(k-1)*gap;
                }
            }
            previous=x;
        }
    }
    std::cout << "bound " << N << " count " << total << " last " << previous << '\n';
    std::cout << "largest gap " << best << " after " << start << '\n';
    for (U k=3; k<=11; ++k)
        std::cout << "length " << k << " count " << count[k] << " first "
                  << first[k] << '\n';
    if (total!=50847534 || best>=2310 || count[11]!=0) return 1;
}
