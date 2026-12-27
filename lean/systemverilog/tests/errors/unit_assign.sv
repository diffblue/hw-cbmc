// a continuous assignment is not a compilation-unit item (A.1.2, A.1.11)
wire w;
assign w = 1'b1;
module m; endmodule
