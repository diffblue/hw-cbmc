// `bind` is a keyword from 1800-2005 on (22.14.6); in Verilog (the
// standard of a `.v` file is 1364-2005) it is an identifier.
module bind(input bind_in, output bind_out);
  wire bind;
  assign bind = bind_in;
  assign bind_out = bind;
endmodule
module m(input a, output b);
  bind bind(a, b);
endmodule
