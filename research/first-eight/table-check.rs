use std::collections::BTreeSet;

fn factors(mut n: u64) -> Vec<u64> {
    let mut p = 2;
    let mut result = Vec::new();
    while p <= n / p {
        while n % p == 0 {
            result.push(p);
            n /= p;
        }
        p += 1;
    }
    if n > 1 {
        result.push(n);
    }
    result
}

fn main() {
    let source = std::fs::read_to_string("source.seq").unwrap();
    let printed: Vec<u64> = source.lines().filter(|s|["%S ", "%T ", "%U "].iter().any(|k|s.starts_with(k)))
        .flat_map(|s|s.splitn(3,' ').nth(2).unwrap().split(',')).filter(|s|!s.is_empty())
        .map(|s|s.parse().unwrap()).collect();
    let table = std::fs::read_to_string("table.txt").unwrap();
    let mut used = BTreeSet::new();
    let mut prev = 0;
    let mut squares = Vec::new();
    let mut weakest = (0, 0, 1);
    let mut outside_cubic_bound = 0;
    let mut rows = 0;
    let mut least_unused = 2u64;
    for (i,row) in table.lines().enumerate() {
        let fields: Vec<u64> = row.split_whitespace().map(|s|s.parse().unwrap()).collect();
        assert_eq!(fields.len(),2);
        assert_eq!(fields[0] as usize,i+1);
        let n = fields[1];
        if i < printed.len() { assert_eq!(n,printed[i]); }
        assert!(n > prev);
        let f = factors(n);
        assert_eq!(f.len(),2,"not semiprime at row {}",i+1);
        assert_eq!(f[0]*f[1],n);
        for &p in &f { assert!(!used.contains(&p)); }
        if f[0] == f[1] { squares.push((i+1,f[0])); }
        let bound = least_unused.pow(3);
        if n >= bound { outside_cubic_bound += 1; }
        if n*weakest.2 > weakest.1*bound {
            weakest = (i+1,n,bound);
        }
        for p in f { used.insert(p); }
        while used.contains(&least_unused) || factors(least_unused).len() != 1 {
            least_unused += 1;
        }
        rows += 1;
        prev = n;
    }
    println!("rows={rows} printed={} primes={} squares={squares:?} first_unused={least_unused} outside_cubic_bound={outside_cubic_bound} weakest={weakest:?}",
        printed.len(),used.len());
}
