// Simultaneous integer greedy expansion, with identical residuals coalesced.
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
using U = std::uint64_t;
struct State { U r, weight, first; };

int main() {
    constexpr U N=1000000, cap=10000000000ULL;
    std::vector<State> active,next;
    std::vector<U> seen(N+1), index(N+1);
    U done=0,steps=0,maxActive=0,last=0,who=0;
    // At time 2 start n=2 and n=1 together, since 1/2 = 2/4.
    active.push_back({2,2,1});
    for (U j=3;j<=N;++j) {
        next.clear();
        U live=0;
        for (auto s:active) {
            if (s.r>=j || s.r==0) return 1;
            U r=2*s.r;
            if (r>=j) r-=j;
            steps+=s.weight;
            if (!r) {
                done+=s.weight;
                if (j>last) {last=j; who=s.first;}
                else who=std::min(who,s.first);
            } else {
                live+=s.weight;
                if (seen[r]!=j) {
                    seen[r]=j;
                    index[r]=next.size();
                    next.push_back({r,s.weight,s.first});
                } else {
                    State &u=next[index[r]];
                    u.weight+=s.weight;
                    u.first=std::min(u.first,s.first);
                }
            }
        }
        if (done+live!=j-1) return 2;
        next.push_back({j,1,j});
        active.swap(next);
        maxActive=std::max(maxActive,U(active.size()));
        if (j%100000==0)
            std::cout<<"through "<<j<<" finished "<<done<<" live "<<live+1
                     <<" states "<<active.size()<<std::endl;
    }
    // No new starts. Follow the remaining representatives to the first zero.
    U at=N;
    for (;active.size()>1 && at<50000000;at+=256) {
        next.clear();
        for (auto s:active) {
            U j=at,r=s.r;
            while (r && j<at+256) {
                ++j;
                r*=2;
                if (r>=j) r-=j;
            }
            steps+=(j-at)*s.weight;
            if (r) next.push_back({r,s.weight,s.first});
            else {
                done+=s.weight;
                if (j>last) {last=j; who=s.first;}
                else if (j==last) who=std::min(who,s.first);
            }
        }
        std::sort(next.begin(),next.end(),[](auto u,auto v){return u.r<v.r;});
        active.clear();
        for (auto s:next) {
            if (!active.empty() && active.back().r==s.r) {
                auto &u=active.back();
                u.weight+=s.weight;
                u.first=std::min(u.first,s.first);
            } else active.push_back(s);
        }
    }
    for (auto s:active) {
        U j=at,r=s.r;
        while (r && j<cap) {
            ++j;
            r*=2;
            if (r>=j) r-=j;
        }
        if (r) { std::cerr<<"inconclusive from "<<s.first<<"\n"; continue; }
        done+=s.weight;
        steps+=(j-at)*s.weight;
        if (j>last) {last=j; who=s.first;}
        else if (j==last) who=std::min(who,s.first);
    }
    if (done!=N) return 4;
    std::cout<<"finished "<<done<<" peak states "<<maxActive<<" weighted steps "<<steps<<"\n";
    std::cout<<"largest endpoint "<<last<<" first start "<<who<<"\n";
}
