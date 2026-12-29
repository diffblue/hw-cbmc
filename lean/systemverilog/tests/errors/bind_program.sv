// a bind directive is not an item of a program (23.11, A.1.7)
module leaf (input logic a); endmodule
module chk (input logic a); endmodule
program prog (input logic a);
  bind leaf chk c (a);
endprogram
module top; logic a; leaf l (a); prog p (a); endmodule
