parameter P = 7;
int v;
typedef enum { A, B } my_enum;

function automatic int f(int x);
  return x + 1;
endfunction

module main;
  p0: assert final (P == 7);
  p1: assert final (v == v);
  p2: assert final (B == 1);
  p3: assert final (f(1) == 2);
endmodule
