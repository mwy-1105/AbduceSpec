
int binarysearch(int* a, int x, int n) {

    int low = -1;
    int high = n;
    int p;

    
    while (low+1 < high) {
        p = (low + high) / 2;
        if (a[p] == x) 
            return p;
        else 
            if (a[p] < x)
            low = p;
            else high = p;
    }
    return -1;
}
