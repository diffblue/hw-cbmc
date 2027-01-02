module drv(output x, input v);
  assign x = v;
endmodule

module main(input a, input b);
  // a net with two drivers (1800-2023 6.6.1), which do not restrict the
  // inputs a and b
  wire w;
  drv d0(w, a);
  drv d1(w, b);

  p0: assert final (a == b);
endmodule
