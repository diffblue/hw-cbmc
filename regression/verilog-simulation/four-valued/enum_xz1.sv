module main;

  // 1800-2017 6.19: names with x or z values
  typedef enum logic [1:0] {IDLE = 2'b00, XX = 2'bxx, ZX = 2'bzx, ONE = 2'b01} state_t;
  state_t s, t;
  localparam state_t P = ZX;

  initial begin
    $display("init %b %s", s, s.name());
    s = ZX;
    $display("zx %b %s", s, s.name());
    $display("param %b", P);
    t = s.next();
    $display("next %b %s", t, t.name());
    t = s.prev();
    $display("prev %b %s", t, t.name());
    $display("eq %b %b %b", s === ZX, s === XX, s == ONE);
    case(s)
      XX: $display("case XX");
      ZX: $display("case ZX");
      default: $display("case default");
    endcase
    // 6.24.2: $cast checks the value including the x and z bits
    $display("cast %0d %0d", $cast(t, 2'bzx), $cast(t, 2'bxz));
    // not the value of a name
    s = state_t'(2'b1z);
    $display("none [%s] %b", s.name(), s.next());
  end

endmodule
