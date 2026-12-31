module top(input clk, input [7:0] in);

  // unnamed generate block, implicitly named genblk1
  generate if (1) begin
    reg [7:0] counter;
    initial counter = 0;
    always @(posedge clk)
      counter = counter + 1;
  end endgenerate

  // named generate block with a nested block
  generate if (1) begin : named
    reg [7:0] last;
    initial last = 0;
    always @(posedge clk)
      last = in;
    if (1) begin : sub
      wire [7:0] twice = last + last;
    end
  end endgenerate

endmodule
