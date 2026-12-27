// Immediate assertions, their path conditions and their names
module sub(input clk, input [3:0] v);
  always @(posedge clk) begin : chk
    q0: assert (v != 9);
  end
endmodule

module main(input clk);
  reg [3:0] x, t;
  initial x = 0;
  always @(posedge clk) x <= x + 1;
  always @(posedge clk) if (x < 2) p0: assert (x < 2);
  always @(posedge clk) if (x < 2) p1: assert property (x < 2);
  always @(posedge clk) begin : blk
    p2: assert (x != 7);
    assert (x != 8);
  end
  always @(posedge clk) case (x)
    3: p3: assert (x == 3);
    default: p4: assert (x != 3);
  endcase
  initial p5: assert (x == 0);
  generate
    if (1) begin : g
      p6: assert property (x != 12);
    end
  endgenerate
  sub s(clk, x);
  assume property (x != 14);
endmodule
