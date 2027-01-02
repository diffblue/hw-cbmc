module main(input a);
  wire w;

  // 1800-2023 6.6.1: two drivers with the same value give this value
  assign w = a;
  assign w = a;

  p0: assert final (w == a);
endmodule
