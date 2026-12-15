// Shared exact statistics for 218, 233, 236, 238.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    constexpr int N=100000000;
    std::vector<bool> prime(N+1,true);
    prime[0]=prime[1]=false;
    for (int p=2;p*p<=N;++p) if (prime[p])
        for (int j=p*p;j<=N;j+=p) prime[j]=false;
    std::array<int,5> thresholds={2,4,6,10,20}, lengths{}, record{}, finish{};
    int count=0,last=0,previous=0,up=0,down=0,tie=0,maximum=0,first=0;
    std::int64_t squares=0, representations=0;
    std::vector<unsigned char> ways(N+1);
    for (int p=2;p<=N;++p) if (prime[p]) {
        for (int b=1;p+b<=N;b*=2) ++ways[p+b];
        if (count) {
            int gap=p-last;
            squares+=std::int64_t(gap)*gap;
            if (count>=2) {
                up+=gap>previous;
                down+=gap<previous;
                tie+=gap==previous;
            }
            previous=gap;
        }
        for (int i=0;i<5;++i) {
            if (count==0 || p-last<=thresholds[i]) {
                lengths[i]=0;
            }
            if (++lengths[i]>record[i]) {
                record[i]=lengths[i];
                finish[i]=p;
            }
        }
        last=p;
        ++count;
    }
    for (int n=1;n<=N;++n) {
        representations+=ways[n];
        if (ways[n]>maximum) { maximum=ways[n]; first=n; }
    }
    if (count!=5761455 || up+down+tie!=count-2) return 1;
    std::cout<<"N "<<N<<" primes "<<count<<" last "<<last<<"\n";
    std::cout<<"up "<<up<<" down "<<down<<" tie "<<tie<<"\n";
    std::cout<<"gaps "<<count-1<<" sum "<<last-2<<" sum of squares "<<squares<<"\n";
    std::cout<<"representations "<<representations<<" maximum "<<maximum<<" first "<<first<<"\n";
    for (int b=1;b<=first;b*=2) if (prime[first-b])
        std::cout<<first<<" = "<<b<<" + "<<first-b<<"\n";
    for (int i=0;i<5;++i)
        std::cout<<"gaps above "<<thresholds[i]<<" longest block "<<record[i]
                 <<" first ends at "<<finish[i]<<"\n";
}
