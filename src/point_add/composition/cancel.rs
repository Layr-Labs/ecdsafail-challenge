use super::Row;
use std::collections::HashMap;

// Gates targeting t commute until a consumer reads t or either control changes.
pub(super) fn cancel(mut rows: Vec<Row>) -> Vec<Row> {
    let mut changes = [0usize;631];
    let mut reads = [0usize;631];
    let mut recent = HashMap::new();
    for i in 0..rows.len() {
        let [op,a,b,c]=rows[i];
        let (target,mut x,mut y)=match op {
            6 if b==u16::MAX => (a,631,631),
            8 if c==u16::MAX => (b,a,631),
            13 => (c,a,b),
            _ => {recent.clear();continue;}
        };
        if x>y {std::mem::swap(&mut x,&mut y);}
        let stamp=|q:u16|if q==631{0}else{changes[q as usize]};
        let key=(target,x,y);
        let basis=(stamp(x),stamp(y),reads[target as usize]);
        if let Some((old,proof))=recent.insert(key,(i,basis)){
            if proof==basis{
                rows[i]=[0;4];rows[old]=[0;4];
                recent.remove(&key);
            }
        }
        if x<631 {reads[x as usize]=i+1;}
        if y<631 {reads[y as usize]=i+1;}
        changes[target as usize]=i+1;
    }
    rows.retain(|r|r[0]!=0);
    rows
}
