// The event control @* is not simulated in ->> (1800-2017 9.4.2.2)

module main;
  event e;
  initial begin
    ->> @* e;
    $display("wrong");
  end
endmodule
