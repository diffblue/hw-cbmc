// an always procedure is not a compilation-unit item (A.1.2, A.1.11)
logic a;
always @(a) $display(a);
module m; endmodule
