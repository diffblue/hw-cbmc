// a final procedure cannot block (9.2.3)
module m;
  logic a;
  final wait (a) $display("a");
endmodule
