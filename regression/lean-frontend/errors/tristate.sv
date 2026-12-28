// two tri-state drivers of one net are not synthesized
module main(input a, input b, input en, output y);
  bufif1 b1(y, a, en);
  bufif0 b2(y, b, en);
endmodule
