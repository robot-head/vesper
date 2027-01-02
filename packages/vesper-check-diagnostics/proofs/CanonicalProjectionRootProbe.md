# Supplemental actual field-root and direct-binding replay

Append the exact fragment below after renaming the original replay main; see CanonicalProjectionReplay.md. The original source and actual normal-emission proof remain unchanged.

```vesper
fn main() -> u64 {
    let mut ck = new_ck();
    ck.exs.push(ex_row(E_NAME,10,11,300,0,0));
    ck.ex_sites.push(101u64);
    ck.exs.push(ex_row(E_FIELD,10,15,0,0,0));
    ck.ex_sites.push(NONE64);
    ck.exs.push(ex_row(E_FIELD,10,20,1,0,0));
    ck.ex_sites.push(NONE64);
    ck.exs.push(ex_row(E_NAME,21,22,301,0,0));
    ck.ex_sites.push(NONE64);
    ck.exs.push(ex_row(E_FIELD,23,24,99,0,0));
    ck.ex_sites.push(NONE64);
    ck.exs.push(ex_row(E_FIELD,25,26,5,0,0));
    ck.ex_sites.push(NONE64);
    let mut qualified = ex_row(E_NAME,27,28,302,0,0);
    qualified.y = 9;
    ck.exs.push(qualified);
    ck.ex_sites.push(102u64);
    ck.exs.push(ex_row(E_OTHER,29,30,0,0,0));
    ck.ex_sites.push(NONE64);
    ck.exs.push(ex_row(E_FIELD,31,32,9,0,0));
    ck.ex_sites.push(NONE64);
    ck.exs.push(ex_row(E_FIELD,33,34,8,0,0));
    ck.ex_sites.push(NONE64);
    if field_root(in ck,2) != 0 { return 101; }
    if field_root(in ck,3) != NONE32 { return 102; }
    if field_root(in ck,4) != NONE32 { return 103; }
    if field_root(in ck,5) != NONE32 { return 104; }
    if field_root(in ck,6) != NONE32 { return 105; }
    if field_root(in ck,7) != NONE32 { return 106; }
    if field_root(in ck,8) != NONE32 { return 107; }
    if field_root(in ck,100) != NONE32 { return 108; }

    let (_,ck0,_) = fixture(0);
    let mut c = ck0;
    let _ = c.exs.try_set(0,ex_row(E_FIELD,469,470,3,0,0));
    c.exs.push(ex_row(E_FIELD,469,470,4,0,0));
    c.ex_sites.push(NONE64);
    c.exs.push(ex_row(E_NAME,469,470,300,0,0));
    c.ex_sites.push(397u64);
    if field_root(in c,0) != 4 { return 109; }
    let (found,call,pos) = direct_argument(in c,469,470,TyPass::Inout);
    if found != 0 || call != 2 || pos != 0 { return 110; }
    42
}
```
