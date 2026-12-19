// The terminals of bidirectional switches (28.8) must be nets: a variable
// terminal is reported as unsupported (exit code 3).
module top;
  logic v;
  wire w;
  tran (v, w);
  initial $display("start");
endmodule
