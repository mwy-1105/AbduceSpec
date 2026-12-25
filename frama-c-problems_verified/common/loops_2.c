int sum(int n) {
    int s = 0;
    int k = 0;
    while(k <= n) {    
        s = s + k;
        k = k + 1;
    }
    return s;
}