// A type weight is a non-negative integer (19.7.1, Table 19-3): the
// value 32'hFFFF_FFFF of the option, an int, is -1.
module m;
  bit [1:0] a;
  covergroup cg;
    type_option.weight = 32'hFFFF_FFFF;
    coverpoint a;
  endgroup
endmodule
