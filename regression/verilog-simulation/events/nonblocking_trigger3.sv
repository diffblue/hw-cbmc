// The event control of ->> (1800-2017 9.4.5, 15.5.1) refers to `this`,
// arguments and automatic variables of a subroutine that has returned.

class C;
  event e, ev;
  task on_ev(int n); ->> repeat (n) @(ev) e; endtask
endclass

module main;
  C x;
  event e, never;
  bit clk = 0;
  int limit = 0, a = 0;

  always #5 clk = !clk;
  always @(posedge clk) limit++;
  always @e $display("%0t: e a=%0d", $time, a);
  initial begin
    x = new;
    forever begin @(x.e); $display("%0t: x.e", $time); end
  end

  task automatic when_reached(int n);
    event unused;
    ->> @(posedge clk iff limit >= n or unused) e;
    a <= @(posedge clk iff limit >= n) n;
  endtask

  task automatic other(int k);
    int v = k;
    #1 $display("%0t: v=%0d", $time, v);
  endtask

  initial begin
    #2 when_reached(2);
    other(100);
    x.on_ev(2);
    other(-100);
    -> x.ev;
    #1 -> x.ev;
    #50 $finish;
  end
endmodule
