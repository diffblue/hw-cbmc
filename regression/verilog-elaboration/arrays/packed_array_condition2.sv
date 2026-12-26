module main(input clk, input [7:0] b);

  // Packed arrays with more than two dimensions, with increasing ranges,
  // of two-valued elements and of packed structs as a condition are true
  // if and only if they are nonzero (1800-2017 7.4.1, 11.4.7, 12.4).
  typedef struct packed { logic [1:0] x, y; } s_t;

  logic [1:0][1:0][1:0] v1;
  bit [0:1][0:3] v2;
  s_t [1:0] v3;

  assign v1 = b;
  assign v2 = b;
  assign v3 = b;

  logic r_if1, r_if2, r_if3;
  always_comb begin
    if(v1) r_if1 = 1; else r_if1 = 0;
    if(v2) r_if2 = 1; else r_if2 = 0;
    if(v3) r_if3 = 1; else r_if3 = 0;
  end

  p1: assert property (@(posedge clk) r_if1 == (b != 0));
  p2: assert property (@(posedge clk) r_if2 == (b != 0));
  p3: assert property (@(posedge clk) r_if3 == (b != 0));
  p4: assert property (@(posedge clk) !v1 == (b == 0));
  p5: assert property (@(posedge clk) !v2 == (b == 0));
  p6: assert property (@(posedge clk) !v3 == (b == 0));

  // not just the least significant bit
  r1: assert property (@(posedge clk) r_if1 == b[0]);
  r2: assert property (@(posedge clk) r_if2 == b[0]);
  r3: assert property (@(posedge clk) r_if3 == b[0]);

endmodule
