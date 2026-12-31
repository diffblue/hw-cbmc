// The nonblocking event trigger ->> (1800-2017 15.5.1): the statement does
// not block, and the event is triggered in the NBA region of the time step
// in which the delay or event control completes.

module child;
  event e;
endmodule

module main;
  event e, ev, go;
  event arr[2];
  int a = 0, b = 0, i = 0;
  bit clk = 0, en = 0;
  child c();

  always @e $display("%0t: e a=%0d b=%0d", $time, a, b);
  always @(c.e) $display("%0t: c.e", $time);
  always @(arr[0]) $display("%0t: arr[0]", $time);
  always @(arr[1]) $display("%0t: arr[1]", $time);

  initial begin
    // the process that waits for the event runs after the NBA region
    #1 a <= 1;
    ->> e;
    b <= 1;
    $display("%0t: not blocked a=%0d b=%0d", $time, a, b);
    #0 $display("%0t: inactive a=%0d b=%0d", $time, a, b);

    // in contrast to ->, a process that starts to wait later in the time
    // step sees the event
    #9 ->> go;
    #0 @go $display("%0t: go", $time);

    // two triggers in one NBA region wake a waiting process once
    #10 ->> e;
    ->> e;

    // a delay
    #10 ->> #5 e;
    a <= #5 2;
    $display("%0t: delay not blocked", $time);

    // the delay 0 is the NBA region of this time step
    #10 a <= #0 3;
    ->> #0 e;
    $strobe("%0t: strobe a=%0d", $time, a);

    // an event control, which sees an event of the same time step
    #10 a <= @(ev) 4;
    ->> @(ev) e;
    -> ev;
    #1 -> ev;

    // an event control with an edge and a condition
    #9 ->> @(posedge clk iff en) e;
    #1 clk = 1;
    #1 clk = 0; en = 1;
    #1 clk = 1;

    // a repeated event control
    #7 a <= repeat (3) @(ev) 5;
    ->> repeat (3) @(ev) e;
    -> ev;
    #1 -> ev;
    #1 -> ev;
    #1 -> ev;

    // no repetition
    #7 ->> repeat (0) @(ev) e;
    ->> repeat (-1) @(ev) c.e;

    // a hierarchical name, and an element of an array, which is selected
    // when the statement is executed
    #10 ->> c.e;
    ->> #1 arr[i];
    i = 1;
    ->> @(ev) arr[i];
    i = 0;
    #2 -> ev;
    #1 $finish;
  end
endmodule
