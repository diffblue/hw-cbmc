module main(input clk);

  reg rx, rz;

  // casex: x and z bits in the case expression are wildcards.
  always @(*) begin
    casex(4'bx0z1)
      4'b1011: rx = 1;
      default: rx = 0;
    endcase
  end

  // casez: z bits in the case expression are wildcards.
  always @(*) begin
    casez(4'b10z1)
      4'b1001: rz = 1;
      default: rz = 0;
    endcase
  end

  p0: assert property (@(posedge clk) rx == 1);
  p1: assert property (@(posedge clk) rz == 1);

  // fails
  p2: assert property (@(posedge clk) 0);

endmodule
