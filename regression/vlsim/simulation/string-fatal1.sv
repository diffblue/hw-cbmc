module top;
  parameter string MSG = "the message";
  string s;
  initial begin
    s = MSG;
    $warning(s);
    #1 $error("%s", {s, "!"});
    $fatal(MSG);
  end
endmodule
