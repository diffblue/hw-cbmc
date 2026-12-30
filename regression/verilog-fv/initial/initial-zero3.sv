module main(input clk);

  // --initial-zero: variables that are never assigned keep the value 0,
  // and registers start at 0.  Nets have no initial value.
  int i;
  bit [3:0] part;
  bit [3:0] arr [0:1];
  struct { int a; bit b; } s;
  typedef union { int i; bit [63:0] w; } u_t;
  u_t u, u_reg;
  typedef enum bit [3:0] { A = 3, B = 0 } e_t;
  e_t e, e_reg;
  real r;
  shortreal sr;
  wire [3:0] n;

  always_ff @(posedge clk) begin
    part[0] <= 1;
    u_reg.w <= 7;
    e_reg <= A;
  end

  p0: assert property (@(posedge clk) i == 0);
  p1: assert property (@(posedge clk) part[3:1] == 0);
  p2: assert property (@(posedge clk) arr[0] == 0 && arr[1] == 0);
  p3: assert property (@(posedge clk) s.a == 0 && s.b == 0);
  p4: assert property (@(posedge clk) u.w == 0 && u.i == 0);
  p5: assert property (@(posedge clk) e == B);
  p6: assert property (@(posedge clk) r == 0.0 && sr == 0.0);
  initial p7: assert property (part == 0 && e_reg == B && u_reg.w == 0);

  // fails: a net is not initialized
  n0: assert property (@(posedge clk) n == 0);

  // fails: a member of the union is assigned
  n1: assert property (@(posedge clk) u_reg.i == 0);

endmodule
