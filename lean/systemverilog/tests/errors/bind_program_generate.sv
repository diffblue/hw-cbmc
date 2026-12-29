// nor of a generate block of a program (23.11, A.1.7, footnote 5 of A.10)
module leaf (input logic a); endmodule
module chk (input logic a); endmodule
program prog (input logic a);
  if (1) begin : g
    bind leaf chk c (a);
  end
endprogram
module top; logic a; leaf l (a); prog p (a); endmodule
