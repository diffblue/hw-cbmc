// 11.9: an assignment to a part of a member that is not the current one
module top;
  typedef struct { int a; int b; } s_t;
  typedef union tagged { void Invalid; int Valid; s_t S; } u_t;
  typedef union tagged packed { void None; bit [6:0] A; bit [3:0] B; } p_t;
  typedef union tagged packed { logic [3:0] A; logic [3:0] B; } l_t;
  u_t v;
  p_t p;
  l_t l;
  int x;
  initial begin
    v = tagged Invalid;
    $display("before");
    v.S.a = 3;
    $display("not reached");
  end
endmodule
