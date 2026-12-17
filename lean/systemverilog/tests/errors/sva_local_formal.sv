// a local variable with the name of a formal argument (16.10)
module m(input logic a, b, input int data_in, data_out);
  sequence sub_seq3(lv);
    int lv;
    (a ##1 !a, lv = data_in) ##1 b && (data_out == lv);
  endsequence
endmodule
