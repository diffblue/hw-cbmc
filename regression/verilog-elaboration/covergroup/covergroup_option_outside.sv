// 19.5: the name of a coverpoint cannot be used in the covergroup to set
// an option ("INVALID use of "e", also syntax error")
module m;
  int x;
  covergroup cg;
    e: coverpoint x {
      option.weight = 2;
    }
    e.option.weight = 2;
  endgroup
endmodule
