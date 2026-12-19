// a concurrent assertion is not a compilation-unit item (A.1.2, A.1.11)
logic clk, a;
assert property (@(posedge clk) a);
module m; endmodule
