-- IEEE 1076-1993 4.3.2: a port of mode out may not be read. (Reading an
-- out port is legal in IEEE 1076-2008 6.5.2.)
entity read_out_port is
  port(a : in bit; b : out bit; c : out bit);
end;
architecture rtl of read_out_port is
begin
  b <= a;
  c <= b; -- illegal: b is an out port
end;
