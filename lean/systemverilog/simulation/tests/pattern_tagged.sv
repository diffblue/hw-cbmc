// tagged patterns (12.6) in a case statement
module top;
  typedef union tagged { void Invalid; int Valid; } VInt;
  VInt v;
  initial begin
    $display("start");
    v = tagged Invalid;
    case (v) matches
      tagged Invalid : $display("invalid");
      tagged Valid .n : $display("valid %0d", n);
    endcase
  end
endmodule
