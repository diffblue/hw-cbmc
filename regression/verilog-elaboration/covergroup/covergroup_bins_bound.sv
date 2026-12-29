module m;
  logic clk;
  logic [3:0] a, b;
  localparam string s = "r";
  covergroup cg @(posedge clk);
    coverpoint a { bins x = {[0:s]}; }
  endgroup
endmodule
