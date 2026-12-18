// a final procedure allows only fork-join_none, like a function (9.2.3)
module m;
  final fork
    $display("a");
  join
endmodule
