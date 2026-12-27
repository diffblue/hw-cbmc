-- IEEE 1076-2008 3.2.4: entity statements shall be passive; the only
-- concurrent statements permitted are concurrent assertions, passive
-- processes and passive procedure calls (likewise 1076-1993 1.1.3).
entity entity_signal_assignment is
  port(a : in bit; o : out bit);
begin
  o <= a; -- illegal: a signal assignment is not passive
end;
architecture rtl of entity_signal_assignment is
begin
end;
