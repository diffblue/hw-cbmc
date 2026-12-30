// Tagged unions (7.3.2, 11.9)
module top;
  typedef union tagged {
    void Invalid;
    int Valid;
  } u_int;
  typedef union tagged packed {
    void None;
    bit [6:0] A;
    bit [3:0] B;
  } p_t;
  u_int a, b, c;
  p_t p, q;
  int x;
  initial begin
    a = tagged Invalid;
    b = tagged Valid(42);
    x = b.Valid;
    $display("x=%0d", x);
    $display("%p %p", a, b);
    c = b;
    $display("c=%p", c);
    b.Valid = 7;
    $display("b.Valid=%0d", b.Valid);
    p = tagged A (85);
    q = tagged B (5);
    $display("%b %b %0d %0d", p, q, p.A, q.B);
    p = tagged None;
    $display("%b %0d", p, $bits(p));
    x = a.Valid;
    $display("not reached");
  end
endmodule
