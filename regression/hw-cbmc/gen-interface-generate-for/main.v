module top(input clk);

  // the blocks of a generate loop are named gen[0], gen[1]
  genvar i;
  generate for (i = 0; i < 2; i = i + 1) begin : gen
    reg [7:0] r;
    always @(posedge clk)
      r = r + 1;
  end endgenerate

endmodule
