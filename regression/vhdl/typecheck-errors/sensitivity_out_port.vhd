-- IEEE 1076-1993 4.3.2 and 9.2: a port of mode out may not be read, and
-- a signal in a sensitivity list is read. (Legal in 1076-2008 6.5.2.)
entity sensitivity_out_port is
  port(a : in bit; b : out bit);
end;
architecture rtl of sensitivity_out_port is
begin
  process(b) -- illegal: b is an out port
  begin
    b <= a;
  end process;
end;
