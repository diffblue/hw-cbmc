// a local variable in a clocking event (16.10)
module m(input logic a, b);
  sequence s;
    logic k = a;
    @(posedge k) a ##1 b;
  endsequence
endmodule
