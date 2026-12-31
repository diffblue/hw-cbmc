// Events and conditions that read a signal through a virtual interface
interface sig_if;
  logic a = 0;
  event e;
endinterface

module main;
  sig_if x(), y();
  virtual sig_if v = x;
  logic q;

  always_comb q = !v.a;

  initial begin
    fork
      @(posedge v.a) $display("%0t posedge", $time);
      @v.e $display("%0t event", $time);
      begin wait(v.a) $display("%0t wait", $time); end
    join_none
    #1 y.a = 0; ->y.e;
    #1 x.a = 1; ->x.e;
    #1 $display("q %0d", q);
    // the condition is read through the new instance
    fork wait(!v.a) $display("%0t other", $time); join_none
    #1 v = y;
    #1 $display("q %0d", q);
    // nonblocking assignments write the instance at the time they execute
    v.a <= 1;
    v = x;
    #1 $display("%0d %0d", x.a, y.a);
  end
endmodule
