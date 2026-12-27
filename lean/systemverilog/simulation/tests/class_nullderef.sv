// 8.4: using a null handle is a run-time error
class C; int x; endclass
module m;
  C c;
  initial begin
    $display("before");
    $display("%0d", c.x);
    $display("after");
  end
endmodule
