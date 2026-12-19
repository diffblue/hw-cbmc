// tri-state primitives are not synthesized
module main(input a, input en, output y);
  bufif1 b1(y, a, en);
endmodule
