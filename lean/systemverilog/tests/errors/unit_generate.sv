// generate constructs and genvars are module items (A.1.4), not
// compilation-unit items (A.1.2, A.1.11)
parameter P = 1;
if (P) begin : g
end
module m; endmodule
