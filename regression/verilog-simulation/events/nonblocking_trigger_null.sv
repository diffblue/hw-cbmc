// The object is evaluated when ->> is executed (1800-2017 15.5.1), not when
// the event is triggered: a null handle is an error at time 1.

class C;
  event e;
endclass

module main;
  C h;
  initial begin
    #1 $display("before");
    ->> #5 h.e;
    $display("wrong");
  end
endmodule
