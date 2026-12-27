// nonblocking event triggers (15.5.1) are not simulated: svsim reports
// them as unsupported (exit 3)
module top;
  event e;
  initial begin
    $display("start");
    ->> e;
  end
endmodule
