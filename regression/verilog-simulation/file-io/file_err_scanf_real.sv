// The number of words of unformatted data is that of an integral variable
module main;
  int r;
  real x;
  initial r = $sscanf("abcdefgh", "%u", x);
endmodule
