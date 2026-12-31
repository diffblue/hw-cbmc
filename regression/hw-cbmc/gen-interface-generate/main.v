module top(input clk);

  reg [7:0] outer;

  // unnamed generate block, implicitly named genblk1
  generate if (1) begin
    reg [7:0] inner;
    always @(posedge clk)
      inner = inner + 1;
  end endgenerate

  // named generate block
  generate if (1) begin : named
    reg flag;
    always @(posedge clk)
      flag = !flag;

    // nested generate block
    if (1) begin : sub
      reg [3:0] deep;
    end
  end endgenerate

  always @(posedge clk)
    outer = outer + 1;

endmodule
