module leaf(input clk);
  // `top' is the named block in the enclosing module mid, not the
  // top-level module: 1800-2017 23.8 looks for the first name in the
  // enclosing scopes, innermost first.
  a: assert property (@(posedge clk) top.x == 5);
endmodule

module mid(input clk);
  initial begin : top
    reg [3:0] x;
    x = 5;
  end

  leaf l(clk);
endmodule

module top(input clk);
  wire [3:0] x = 9;
  mid m(clk);
endmodule
