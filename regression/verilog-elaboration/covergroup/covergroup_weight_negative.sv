// A weight is a non-negative integer (19.7, Table 19-1): a negative
// constant weight in the declaration is an error.
module m;
  bit [1:0] a;
  covergroup cg;
    coverpoint a { option.weight = -2; }
  endgroup
endmodule
