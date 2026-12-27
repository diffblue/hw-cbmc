// enum name ranges (6.19.2), enum names with x/z values (6.19),
// specparams (6.20.5), string literals assigned to unpacked arrays of
// bytes (5.9), replication in structure patterns (10.9.2), shallow
// copies (8.12) and nonblocking event triggers (15.5.1)
module misc_decls;
  enum {start = 10, stop[11:13], go[2] = 20, back[3:1]} e;
  enum integer {ia = 0, ib = 'x, ic = 1} xe;
  enum logic [1:0] {la = 2'b00, lb = 2'b1x, lc = 2'b11} le;
  specparam tdelay = 50, trise = 1.5;
  specparam [7:0] tbyte = 8'h10;
  byte bytes [3:0] = "hi2";
  byte bq [$];
  struct {int X, Y, Z;} xyz = '{3{1}};
  typedef struct {int a, b[4];} ab_t;
  ab_t v1 [1:0][2:0];
  int a, b, c;
  event ev;

  class C;
    int x;
  endclass
  C c1, c2;

  initial begin
    e = stop12;
    e = back1;
    e = go1;
    bq = "abc";
    v1 = '{2{'{3{'{a, '{2{b, c}}}}}}};
    c1 = new;
    c2 = new c1;
    #tdelay;
    ->> ev;
    ->> #5 ev;
    ->> @(posedge a[0]) ev;
  end
endmodule
