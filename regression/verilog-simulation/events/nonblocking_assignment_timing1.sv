// Intra-assignment timing controls of nonblocking assignments
// (1800-2017 9.4.5, 10.4.2)

module main;
  int a = 0, b = 0, m[2], i = 0;
  event ev;

  initial begin
    m[0] = 0;
    m[1] = 0;

    // with the delay 0, the update is in the NBA region of this time step
    #1 a <= #0 1;
    $strobe("strobe a=%0d", a);

    // the statement waits for the event from its execution on
    b <= @(ev) 1;
    -> ev;
    #1 $display("b=%0d", b);

    // the index is evaluated when the statement is executed
    m[i] <= @(ev) 7;
    i = 1;
    #1 -> ev;
    #1 $display("m[0]=%0d m[1]=%0d", m[0], m[1]);
    m[i] <= repeat (2) @(ev) 8;
    i = 0;
    -> ev;
    #1 $display("m[0]=%0d m[1]=%0d", m[0], m[1]);
    -> ev;
    #1 $display("m[0]=%0d m[1]=%0d", m[0], m[1]);
  end
endmodule
