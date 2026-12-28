parameter N = 4;

module sub #(parameter W = 1)(input clk);
  a: assert property (@(posedge clk) W == 4);
endmodule

module top(input clk);
  if(1) begin : N
    wire x = 1;
  end

  // N is the generate block, which hides the parameter in the
  // compilation-unit scope
  sub #(.W(N)) s(clk);
endmodule
